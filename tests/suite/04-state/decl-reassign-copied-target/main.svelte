<script>
	let foo = { value: 'a' };
	let state1 = $state(foo);
	let state2 = $state(foo);
</script>

<button
	onclick={() => {
		let new_state1 = {};
		let new_state2 = {};
		Reflect.ownKeys(foo).forEach((k) => {
			new_state1[k] = foo[k];
			new_state2[k] = foo[k];
		});
		new_state1.value = 'b';
		new_state2.value = 'b';
		state1 = new_state1;
		state2 = Object.freeze(new_state2);
	}}
>state1.value: {state1.value} state2.value: {state2.value}</button>
