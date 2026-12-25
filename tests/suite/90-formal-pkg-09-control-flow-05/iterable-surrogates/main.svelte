<script>
	let c = $state.raw('\ud83d\ude00');
	const steps = [
		() => { c = '\ud83d\u0061'; },
		() => { c = '\ude00\ud83d'; },
		() => { c = '\ud83d\ud83d\ude00\ude00'; },
	];
	let step = 0;
</script>

<output>{#each c as x, i}<p>{i}:{x.length}</p>{:else}<i>none</i>{/each}</output>
<button onclick={() => steps[step++]()}>next</button>
