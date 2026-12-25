<script>
	let x = 0;
</script>

{(() => {
	$: x = 1;
})()}
{#each (() => {
	$: return [1];
})() as i}{i}{/each}
{#if (() => {
	$: return x;
})()}a{/if}
{@html (() => {
	$: return "b";
})()}
<p {...(() => {
	$: return {};
})()} style:color={(() => {
	$: return "red";
})()}></p>
