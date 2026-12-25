<script>
	import { writable } from 'svelte/store';
	import Foo from './Foo.svelte';
	const a = writable(1);
</script>

<Foo let:a x={$a}>{a}<p slot="s" title={$a}>{$a}</p></Foo>
