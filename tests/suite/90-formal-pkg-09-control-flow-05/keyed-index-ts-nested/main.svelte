<script lang="ts">
	let c: any = $state.raw(["a", "b"]);
	const steps = [
		() => { c = ["c"]; },
		() => { c = ["c", "a", "b"]; },
	];
	let step = 0;
</script>

<output>{#each c, i (((i as any)!) satisfies number)}<p>item {i}</p>{:else}<i>none</i>{/each}</output>
<button onclick={() => steps[step++]()}>next</button>
