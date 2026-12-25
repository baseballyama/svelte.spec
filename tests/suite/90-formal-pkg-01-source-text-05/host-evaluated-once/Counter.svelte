<script module>
	import { item, log, show } from './log.js';
	item('Counter.svelte', 'module', 0);
	let created = 0;
	item('Counter.svelte', 'module', 1);
	log('module');
	item('Counter.svelte', 'module', 2);
	export const total = $state({ n: 0 });
	item('Counter.svelte', 'module', 3);
	created += 100;
</script>

<script>
	item('Counter.svelte', 'instance', 0);
	log('before');
	item('Counter.svelte', 'instance', 1);
	created += 1;
	item('Counter.svelte', 'instance', 2);
	const id = created;
	item('Counter.svelte', 'instance', 3);
	let own = $state(id);
	item('Counter.svelte', 'instance', 4);
	total.n += 1;
	item('Counter.svelte', 'instance', 5);
	export { id, own, created };
	item('Counter.svelte', 'instance', 6);
	$effect(() => void show('Counter.svelte', 2, own));
	item('Counter.svelte', 'instance', 7);
	log(id);
</script>

<p>{show('Counter.svelte', 0, id)}</p>
<p>{show('Counter.svelte', 1, own + '')}</p>
