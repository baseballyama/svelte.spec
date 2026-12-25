<script>
	import Foo from './Foo.svelte';
	import { a } from './x.js';
</script>

<Foo bind:this={a} />
