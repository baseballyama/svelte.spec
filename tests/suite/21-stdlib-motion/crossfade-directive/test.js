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
	spec: ["lib.transition.crossfade.directive"],
	description: "out:send and in:receive with the same key in one flush use the counterpart configuration; a lone element uses the fallback",
	modes: ["client","server","hydrate"],
	html: "<button>swap</button><button>hide</button><p id=\"a\">a</p>",
	kind: "runtime",
	test({ target, assert, flushSync, raf, window }) {
		const proto = window.Element.prototype;
		const original = proto.getBoundingClientRect;
		proto.getBoundingClientRect = function () {
			const x = this.id === 'a' ? 0 : 30;
			const y = this.id === 'a' ? 0 : 40;
			return { left: x, top: y, width: 10, height: 10, right: x + 10, bottom: y + 10, x, y };
		};
		try {
			const [swap, hide] = target.querySelectorAll('button');
			swap.click();
			flushSync();
			const a = target.querySelector('#a');
			const b = target.querySelector('#b');
			assert.ok(a && b, 'both elements are in the document');
			raf.tick(100);
			// the CSSOM serializes \`top left\` as \`left top\`
			assert.equal(a.style.transformOrigin, 'left top');
			assert.equal(b.style.transformOrigin, 'left top');
			assert.match(a.style.transform, /translate\(/);
			assert.match(b.style.transform, /translate\(/);
			raf.tick(201);
			assert.equal(target.querySelector('#a'), null);

			hide.click();
			flushSync();
			raf.tick(250);
			assert.equal(b.style.transformOrigin, '');
			// the fallback outro (duration 100) started at time 201; the exact frame timing is owned by the transitions chapter
			const opacity = Number(b.style.opacity);
			assert.ok(opacity > 0.4 && opacity < 0.6, 'fallback outro opacity ' + opacity);
			raf.tick(302);
			assert.htmlEqual(target.innerHTML, '<button>swap</button><button>hide</button>');
		} finally {
			proto.getBoundingClientRect = original;
		}
	},
});
