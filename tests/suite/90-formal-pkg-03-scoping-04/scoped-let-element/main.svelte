<script>
	import { writable } from 'svelte/store';
	import Foo from './Foo.svelte';
	const a = writable(1);
</script>

<Foo><p slot="s" let:a title={$a}></p></Foo>
