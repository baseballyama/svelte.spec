<script>
	import Show from './Show.svelte';
	const extra = { b: undefined };
	const nothing = null;
</script>

<Show a={undefined} {...extra} {...nothing}>{#snippet c()}{/snippet}</Show>
