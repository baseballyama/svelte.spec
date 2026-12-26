<script>
	import C from './C.svelte';
</script>

<C>{#snippet r()}<i>a</i>{/snippet}</C>

<style>
	i + i { color: red; }
</style>
