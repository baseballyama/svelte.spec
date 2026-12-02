<script module>
	class SomeLogic {
		someValue = $state(0);
		isAboveThree = $derived(this.someValue > 3);
		trigger() {
			this.someValue++;
		}
		reset() {
			this.someValue = 0;
		}
	}

	const someLogic = new SomeLogic();
</script>

<script>
	someLogic.reset();
	let localDerived = $derived(someLogic.someValue > 3);

	$effect(() => {
		console.log(someLogic.someValue);
	});
	$effect(() => {
		console.log('class ' + someLogic.isAboveThree);
	});
	$effect(() => {
		console.log('local ' + localDerived);
	});
</script>

<button onclick={() => someLogic.trigger()}>clicks: {someLogic.someValue}</button>
