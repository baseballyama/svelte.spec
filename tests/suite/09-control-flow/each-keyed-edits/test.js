import { defineTest } from '#harness';

export default defineTest({
	spec: ['each.keyed.insert', 'each.keyed.remove', 'each.keyed.reuse', 'each.keyed.order', 'each.keyed.index'],
	description: 'Keyed each blocks handle filling from empty, inserting at the start and end, removing the first item, swapping the ends, moving the first item to the end and clearing, reusing the nodes of surviving items',
	kind: 'runtime',
	html: '<button>fill</button><button>unshift</button><button>shift</button><button>push</button><button>swap ends</button><button>rotate</button><button>clear</button><p></p>',

	test({ target, assert, flushSync }) {
		const [fill, unshift, shift, push, swap, rotate, clear] = target.querySelectorAll('button');
		const [p] = target.querySelectorAll('p');
		const nodes = () => Object.fromEntries([...p.children].map((s) => [s.textContent.slice(1), s]));
		const step = (button, html) => {
			const before = nodes();
			button.click();
			flushSync();
			assert.htmlEqual(p.innerHTML, html);
			for (const [k, node] of Object.entries(nodes())) {
				if (before[k]) assert.equal(node, before[k], 'reused ' + k);
			}
		};

		step(fill, '<span>0a</span><span>1b</span><span>2c</span><span>3d</span><span>4e</span>');
		step(unshift, '<span>0x</span><span>1a</span><span>2b</span><span>3c</span><span>4d</span><span>5e</span>');
		step(shift, '<span>0a</span><span>1b</span><span>2c</span><span>3d</span><span>4e</span>');
		step(push, '<span>0a</span><span>1b</span><span>2c</span><span>3d</span><span>4e</span><span>5y</span>');
		step(swap, '<span>0y</span><span>1b</span><span>2c</span><span>3d</span><span>4e</span><span>5a</span>');
		step(rotate, '<span>0b</span><span>1c</span><span>2d</span><span>3e</span><span>4a</span><span>5y</span>');
		step(clear, '');
		step(fill, '<span>0a</span><span>1b</span><span>2c</span><span>3d</span><span>4e</span>');
	}
});
