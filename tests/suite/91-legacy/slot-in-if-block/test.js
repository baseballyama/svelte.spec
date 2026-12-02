import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.slot.default', 'legacy.slot.content-scope'],
	description: 'Slot content inside an if block of the child is removed and re-created with the current state of the parent',
	kind: 'runtime',
	html: '<button>toggle</button><div><span>0</span></div><button>inc</button>',
	test({ target, assert, flushSync }) {
		const [toggle, inc] = target.querySelectorAll('button');
		toggle.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>toggle</button><button>inc</button>');
		inc.click();
		flushSync();
		toggle.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>toggle</button><div><span>1</span></div><button>inc</button>');
		inc.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>toggle</button><div><span>2</span></div><button>inc</button>');
	}
});
