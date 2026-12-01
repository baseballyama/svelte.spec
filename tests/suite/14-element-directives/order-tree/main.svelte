<script>
	import Child from './Child.svelte';
	const log = (label) => () => console.log(label);
	const outer = log('outer');
	const inner = log('inner');
	const sibling = log('sibling');
	let show = true;
</script>

<section use:outer>
	<div use:inner>
		<span {@attach log('innermost')}></span>
	</div>
	{#if show}
		<em {@attach log('in block')}></em>
	{/if}
	<Child />
</section>
<p use:sibling></p>
