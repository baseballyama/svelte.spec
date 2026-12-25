<script>
	let a = $state(1);
	let b = $state(1);

	// reads its state in the `then` getter, not when it is created
	const first = {
		get then() {
			const value = a;
			return (resolve) => resolve(value);
		}
	};
	const second = {
		get then() {
			const value = b;
			return (resolve) => resolve(value);
		}
	};
</script>

<button onclick={() => a++}>a</button>
<button onclick={() => b++}>b</button>
<p>{(await first) + ' ' + (await second)}</p>
