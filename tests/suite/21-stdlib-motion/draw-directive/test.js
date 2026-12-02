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
export default defineTest({
	spec: ["lib.transition.directive","lib.transition.draw.css","lib.transition.draw.length"],
	description: "in:draw on an SVG path animates stroke-dashoffset from the path length to 0 (getTotalLength is stubbed: jsdom has no SVG geometry)",
	html: "<button>toggle</button><svg></svg>",
	kind: "runtime",
	test({ target, assert, flushSync, raf, window }) {
		const proto = window.SVGElement.prototype;
		const had = Object.prototype.hasOwnProperty.call(proto, 'getTotalLength');
		const original = proto.getTotalLength;
		proto.getTotalLength = () => 80;
		try {
			target.querySelector('button').click();
			flushSync();
			const path = target.querySelector('path');
			raf.tick(50);
			assert.equal(parseFloat(path.style.strokeDasharray), 80);
			assert.ok(Math.abs(parseFloat(path.style.strokeDashoffset) - 40) < 2, 'offset ' + path.style.strokeDashoffset);
			raf.tick(101);
			assert.equal(path.style.strokeDashoffset, '');
		} finally {
			if (had) proto.getTotalLength = original;
			else delete proto.getTotalLength;
		}
	},
});
