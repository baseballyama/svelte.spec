import { defineTest } from '#harness';

const HTML = 'http://www.w3.org/1999/xhtml';
const SVG = 'http://www.w3.org/2000/svg';
const MATHML = 'http://www.w3.org/1998/Math/MathML';

export default defineTest({
	spec: ['html-tag.namespace', 'html-tag.only-child'],
	description:
		'The markup of an HTML tag that is the only child of an integration point (desc, title, mi) creates HTML elements, because the parent is the parsing context; so does the content of an integration point in the markup (foreignObject). In g and mrow the elements are SVG and MathML elements',
	kind: 'runtime',
	html: '<button>change</button><svg><desc><x-a>1</x-a></desc><title><x-a>1</x-a></title><g><x-a>1</x-a></g></svg><svg><foreignObject><x-a>3</x-a></foreignObject></svg><math><mi><x-a>1</x-a></mi><mrow><x-a>1</x-a></mrow></math>',

	test({ target, assert, flushSync }) {
		const check = (text) => {
			const elements = [...target.querySelectorAll('*')].filter((e) => e.localName === 'x-a');
			assert.deepEqual(
				elements.map((e) => [e.parentNode.localName, e.namespaceURI, e.textContent]),
				[
					['desc', HTML, text],
					['title', HTML, text],
					['g', SVG, text],
					['foreignObject', HTML, '3'],
					['mi', HTML, text],
					['mrow', MATHML, text]
				]
			);
		};
		check('1');
		target.querySelector('button').click();
		flushSync();
		check('2');
	}
});
