<script>
	let show = $state(true);
</script>

<button onclick={() => (show = !show)}>go</button>
<div>{#if show}<!-- a --><p>x</p><!-- b -->{/if}</div>
