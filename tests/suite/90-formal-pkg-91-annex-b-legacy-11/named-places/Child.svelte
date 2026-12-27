<script>
	let on = true;
</script>

<div><slot name="x" />{#if on}<slot name="y" />{:else}<slot name="x" />{/if}</div>{#each [1, 2] as i}<li>{i}<slot name="X" /></li>{/each}<button onclick={() => { on = !on }}>x</button>
