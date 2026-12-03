import { defineTest } from '#harness';

export default defineTest({
	spec: ["derived.lazy.recompute","derived.read.current","derived.deps.sync"],
	description: "A derived created in an event handler, exposed through a getter of a state object and read by an if branch that is destroyed and re-created, stays reactive to its dependency (ported from runtime-runes/derived-unowned-9)",
	kind: 'runtime',
	modes: ["client","server","hydrate"],
	test({ assert, target, logs, flushSync, raf }) {
		const [a, b] = target.querySelectorAll('button');
		a.click();
		b.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>a</button><button>b</button><div>1</div> double: 2');
		a.click();
		b.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>a</button><button>b</button><div>2</div> double: 4');
		a.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>a</button><button>b</button><div>3</div> double: 6');
		a.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>a</button><button>b</button><div>4</div> double: 8');
		a.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>a</button><button>b</button><div>5</div>');
		a.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>a</button><button>b</button><div>6</div> double: 12');
		a.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>a</button><button>b</button><div>7</div> double: 14');
	}
});
