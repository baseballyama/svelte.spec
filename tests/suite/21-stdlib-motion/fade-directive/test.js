import { defineTest } from '#harness';

const EPS = 1e-9;
/** Number comparison with the rounding tolerance of the chapter conventions. */
function close(assert, actual, expected, message = '') {
	if (Number.isNaN(expected)) return assert.ok(Number.isNaN(actual), message + ': expected NaN, got ' + actual);
	assert.equal(typeof actual, 'number', message + ': not a number: ' + actual);
	assert.ok(
		Math.abs(actual - expected) <= EPS * Math.max(1, Math.abs(expected)),
		message + ': ' + actual + ' is not ' + expected
	);
}
/** Parses CSS text into [property, value] pairs, normalizing insignificant white space. */
function decls(css) {
	return css
		.split(';')
		.map((s) => s.trim())
		.filter(Boolean)
		.map((s) => {
			const i = s.indexOf(':');
			const value = s
				.slice(i + 1)
				.trim()
				.replace(/\s+/g, ' ')
				.replace(/\s*,\s*/g, ', ')
				.replace(/\(\s+/g, '(')
				.replace(/\s+\)/g, ')');
			return [s.slice(0, i).trim(), value];
		});
}

/** Creates an element in the document with the given inline style. */
function el(style = '', tag = 'div') {
	const node = document.createElement(tag);
	node.style.cssText = style;
	document.body.append(node);
	return node;
}
const T_SAMPLES = [0, 0.1, 0.25, 0.5, 0.7, 0.9, 1];
function sameEasing(assert, actual, expected, message) {
	assert.equal(typeof actual, 'function', message);
	for (const t of T_SAMPLES) close(assert, actual(t), expected(t), message + ' at ' + t);
}

export default defineTest({
	spec: ["lib.transition.directive"],
	description: "transition:fade fades an element out and in, with opacity t * o",
	modes: ["client","server","hydrate"],
	html: "<button>toggle</button><p>hello</p>",
	kind: "runtime",
	test({ target, assert, flushSync, raf }) {
		const [button] = target.querySelectorAll('button');
		button.click();
		flushSync();
		const p = target.querySelector('p');
		raf.tick(50);
		close(assert, Number(p.style.opacity), 0.5, 'outro half way');
		raf.tick(101);
		assert.equal(target.querySelector('p'), null);
		button.click();
		flushSync();
		const p2 = target.querySelector('p');
		raf.tick(126);
		close(assert, Number(p2.style.opacity), 0.25, 'intro a quarter of the way');
		raf.tick(300);
		assert.htmlEqual(target.innerHTML, '<button>toggle</button><p>hello</p>');
	},
});
