import { defineTest } from '#harness';

export default defineTest({
	spec: ['sec-legacyeachitemassign', 'legacy.state.each-item-assign', 'legacy.state.each-item'],
	description: 'Assigning an each item, or a member of it, evaluates to the assigned value (LegacyEachItemAssign, step 4)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { runes: false },
	html: '<button>1</button><button>1</button><button>1</button>',

	test({ target, assert, logs, flushSync }) {
		const [member, item, number] = target.querySelectorAll('button');
		const click = (button) => {
			button.click();
			flushSync();
		};
		click(member);
		click(number);
		assert.htmlEqual(target.innerHTML, '<button>5</button><button>5</button><button>7</button>');
		assert.deepEqual(logs, [5, 7]);
		click(item);
		assert.htmlEqual(target.innerHTML, '<button>6</button><button>6</button><button>7</button>');
		assert.deepEqual(logs, [5, 7, 6]);
	}
});
