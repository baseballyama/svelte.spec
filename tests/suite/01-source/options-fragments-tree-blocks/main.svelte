<script>
	let items = $state(['a']);
	let show = $state(true);
</script>

<button onclick={() => { items.push('b'); show = !show; }}>x</button>
{#if show}<p>shown</p>{:else}<span>hidden</span>{/if}
<ul>{#each items as item}<li>{item}</li>{/each}</ul>
