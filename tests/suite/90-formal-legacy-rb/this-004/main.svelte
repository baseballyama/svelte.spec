<script>
	import { onMount } from 'svelte';
	import { createClassComponent } from 'svelte/legacy';
	import C0 from './C0.svelte';
	import { fires, box, show } from './reg.js';

	/** The program: I.$on, its removers, dispatches from instance d (sec-annex-d-legacy-rb). */
	const ops = [{"fire":[2,"b"]},{"on":["a",1]},{"off":["a",1]},{"on":["b",2]},{"fire":[0,"a"]},{"on":["a",3]},{"fire":[1,"a"]},{"on":["b",4]},{"off":["b",4]},{"fire":[1,"b"]}];

	let container;
	onMount(() => {
		const I = createClassComponent({ component: C0, target: container });
		box.inst = I;
		const rm = new Map();
		for (const o of ops) {
			if (o.on) {
				const [t, f] = o.on;
				rm.set(t + ':' + f, I.$on(t, function () {
					console.log(f + ':' + show(this));
				}));
			} else if (o.off) rm.get(o.off[0] + ':' + o.off[1])();
			else fires[o.fire[0]](o.fire[1]);
		}
		return () => I.$destroy();
	});
</script>

<div bind:this={container}></div>
