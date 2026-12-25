<script lang="ts">
	let c: any = $state.raw(["a", "b", "c"]);
	const steps = [
		() => { c = ["c", "a", "b"]; },
		() => { c = ["b", "d"]; },
	];
	let step = 0;
</script>

<output>{#each c as x, i (x as string)}<p>{i}:{x}</p>{:else}<i>none</i>{/each}</output>
<button onclick={() => steps[step++]()}>next</button>
