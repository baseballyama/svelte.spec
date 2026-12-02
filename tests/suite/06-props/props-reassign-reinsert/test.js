import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.reassign.local'],
	description: 'Local assignments belong to the component instance: inside an each block each instance keeps its own value, and an instance created again after removal starts from the value passed by the parent',
	kind: 'runtime',
	html: '<button>toggle</button><button>a</button><button>b</button>',

	test({ target, assert, flushSync }) {
		const [toggle, a] = target.querySelectorAll('button');
		a.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>toggle</button><button>a!</button><button>b</button>');
		toggle.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>toggle</button>');
		toggle.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>toggle</button><button>a</button><button>b</button>');
	}
});
