import { defineTest } from '#harness';

export default defineTest({
	spec: ['scope.shadowing', 'scope.fragment'],
	description: 'Context names and {@const} names of a nested each block shadow those of the outer block only inside the nested block, initially and after an update',
	kind: 'runtime',
	html: '<b>7</b><u>11</u><u>15</u><i>7</i><b>19</b><u>23</u><i>19</i><button>x</button>',

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<b>7</b><u>106</u><u>15</u><i>7</i><b>19</b><u>23</u><i>19</i><button>x</button>');
	}
});
