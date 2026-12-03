import { defineTest } from '#harness';

const buttons = '<button></button><button></button><button></button><button></button>';

export default defineTest({
	spec: ['legacy.props.rest-props', 'legacy.reactive.dollar-props'],
	description: '$$restProps excludes declared props and exports (also a function export); reactive statements and a spread that read it follow changes of rest props, including keys added by a spread (ported from runtime-legacy/rest-props-without-props)',
	kind: 'runtime',
	html: `<div>Length: 3</div><div>Values: 4,5,1</div><div d="4" e="5" foo="1"></div>${buttons}`,
	test({ target, assert, flushSync }) {
		const [b1, b2, b3, b4] = target.querySelectorAll('button');
		b1.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, `<div>Length: 3</div><div>Values: 4,5,1</div><div d="4" e="5" foo="1"></div>${buttons}`);
		b2.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, `<div>Length: 3</div><div>Values: 34,5,1</div><div d="34" e="5" foo="1"></div>${buttons}`);
		b3.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, `<div>Length: 3</div><div>Values: 34,5,31</div><div d="34" e="5" foo="31"></div>${buttons}`);
		b4.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, `<div>Length: 4</div><div>Values: 34,5,31,2</div><div d="34" e="5" foo="31" bar="2"></div>${buttons}`);
	}
});
