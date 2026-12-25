<script>
	import { writable } from 'svelte/store';
	import Foo from './Foo.svelte';

	const a = writable(0);
</script>

<Foo let:a><p>{$a}</p></Foo>
