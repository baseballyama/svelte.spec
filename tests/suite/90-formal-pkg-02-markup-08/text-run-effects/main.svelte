<script>
	let a = $state(1);
	let b = $state(2);
	const ops = [
		() => { a = 2; },
		() => { a = 2; },
		() => { b = 3; },
		() => { a = 5; b = 0; },
		() => {  }
	];
	const see = (run, value) => {
		console.log(run);
		return value;
	};
</script>

<p>[{see(0, a)}]</p>
<p>[{see(1, b)}]</p>
<p>[{see(2, a + b)}]</p>
<p>[{see(3, a > 1 ? 'x' : 'y')}]</p>
<p>[{see(4, 'k' + 1)}]</p>
{#each ops as op}
	<button onclick={op}>write</button>
{/each}
