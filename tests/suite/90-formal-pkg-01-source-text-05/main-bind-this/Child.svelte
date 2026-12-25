<script module>
	import { item, log, show } from './log.js';
	item('Child.svelte', 'module', 0);
	export const ofChild = 'module';
</script>

<script>
	item('Child.svelte', 'instance', 0);
	let n = $state(11);
	item('Child.svelte', 'instance', 1);
	let box = $state({ v: 'v' });
	item('Child.svelte', 'instance', 2);
	export const label = 'label';
	item('Child.svelte', 'instance', 3);
	log(label + n);
	item('Child.svelte', 'instance', 4);
	export { n, box };
</script>

<p>{show('Child.svelte', 0, n)}</p>
<p>{show('Child.svelte', 1, box.v)}</p>
