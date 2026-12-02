<script>
	import { writable } from 'svelte/store';
	const count = writable(0);
	$count += 1;
	$count += 1;
	$count += 1;
	const obj = writable({ name: 'foo' });
	$obj = { name: 'bar' };
	const clone = structuredClone($obj);
</script>

<p>{$count} {clone.name}</p>
