<script>
	let calls = 0;
	let n = $state(0);
	const thenable = {
		then() {
			calls++;
		}
	};
	function get(n) {
		return thenable;
	}
</script>

<button onclick={() => n++}>rerun</button>
<button onclick={() => console.log(calls)}>log</button>
<output>{#await get(n)}<i>pending</i>{/await}</output>
