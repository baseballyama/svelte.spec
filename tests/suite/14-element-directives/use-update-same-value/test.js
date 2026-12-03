import { defineTest } from '#harness';

export default defineTest({
	spec: ['use.update.comparison', 'use.update'],
	description: 'After a first update call, re-evaluating the parameter to the same object or function calls update again, while the same primitive value (including NaN, equal to itself under SafeEquals) does not',
	kind: 'runtime',
	html: '<button>tick</button><div></div><span></span><p></p><i></i>',
	test({ target, assert, logs, flushSync }) {
		const tick = target.querySelector('button');
		const round = () => {
			logs.length = 0;
			tick.click();
			flushSync();
			return logs.map(String).sort();
		};
		assert.deepEqual(round(), ['update,DIV,obj', 'update,I,x', 'update,P,NaN', 'update,SPAN,fn'], 'first re-evaluation updates every directive');
		assert.deepEqual(round(), ['update,DIV,obj', 'update,SPAN,fn'], 'same object and function: update again');
		assert.deepEqual(round(), ['update,DIV,obj', 'update,SPAN,fn'], 'and again');
	}
});
