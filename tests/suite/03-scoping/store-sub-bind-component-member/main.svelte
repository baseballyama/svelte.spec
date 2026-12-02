<script>
	import { writable } from 'svelte/store';
	import Child from './Child.svelte';
	let a = writable({ value: 'a' });
	let b = writable({ nested: { value: 'b' } });
	a.subscribe((v) => console.log('a', v.value));
</script>

<Child bind:value={$a.value} />
<Child bind:value={$b.nested.value} />
<p>{$a.value} {$b.nested.value}</p>
