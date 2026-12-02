<script>
	function createState(init) {
		let values = $state(init);

		return {
			get workedValues() {
				let result = [];
				for (const value of values) {
					if (value === undefined) {
						throw new Error('undefined found');
					}
					result.push(value);
				}
				return result;
			},

			doSplice() {
				values.splice(0, 1);
			}
		};
	}

	const myState = createState([1, 2, 3, 7]);

	$inspect(myState.workedValues).with((type, value) => console.log(type, value));
</script>

<button onclick={() => myState.doSplice()}>delete</button>
