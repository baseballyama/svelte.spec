<script>
	import { x } from './x.js';
	import Foo from './Foo.svelte';
	const a = $state(1);
	let o = $state({});
</script>

<p {@attach () => { a = 2; }}></p>
