<svelte:options runes={false} />

<script>
	import Child from './Child.svelte';
	let on = true;
</script>

{#snippet s()}S{/snippet}<Child children={s} /><Child children={1} /><Child children="text" /><Child children={on} /><Child children /><Child children={0} /><Child children="" /><Child children={!on} /><Child children={s}>content</Child><Child children={s}><b slot="x">x</b></Child>
