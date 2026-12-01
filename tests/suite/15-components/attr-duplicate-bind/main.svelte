<script>
	import Foo from './Foo.svelte';
	let a = $state(1);
</script>

<Foo a={1} bind:a />
