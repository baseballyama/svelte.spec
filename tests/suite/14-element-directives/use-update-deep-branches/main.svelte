<script>
	import { SvelteDate } from 'svelte/reactivity';

	class Counter {
		count = $state(0);
	}

	const dated = $state({ date: new SvelteDate(0) });
	const counted = $state({ counter: new Counter() });
	const cyclic = $state({ n: 0 });
	cyclic.self = cyclic;

	const inner = $state({ v: 0 });
	const target = new EventTarget();
	target.inner = inner;
	const holder = $state({ target });
	const nested = { wrap: { inner } };

	function act(node, value) {
		const label = node.id;
		return {
			update() {
				console.log(label);
			}
		};
	}
</script>

<button onclick={() => dated.date.setTime(5)}>date</button>
<button onclick={() => counted.counter.count++}>getter</button>
<button onclick={() => cyclic.n++}>cycle</button>
<button onclick={() => inner.v++}>inner</button>

<div id="date" use:act={dated}></div>
<div id="getter" use:act={counted}></div>
<div id="cycle" use:act={cyclic}></div>
<div id="event-target" use:act={target}></div>
<div id="in-event-target" use:act={holder}></div>
<div id="nested" use:act={nested}></div>
<div id="direct" use:act={{ inner }}></div>
