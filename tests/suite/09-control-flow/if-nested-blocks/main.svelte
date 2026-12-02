<script>
	let outer = $state(true);
	let inner = $state(true);
	let items = $state(['a', 'b']);
</script>

<button onclick={() => (outer = !outer)}>outer</button>
<button onclick={() => (inner = !inner)}>inner</button>
<button onclick={() => items.push('c')}>push</button>
<output>{#if outer}<div>{#each items as item}{#if inner}<b>{item}</b>{:else}<i>{item}</i>{/if}{/each}</div>{:else}<p>off</p>{/if}</output>
