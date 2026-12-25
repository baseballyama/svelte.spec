<button onclick={() => {
	const a = () => {
		// svelte-ignore perf_avoid_nested_class
		class A {}
		return A;
	};
	class B {}
	return [a, B];
}}>x</button>
<button onclick={/* svelte-ignore perf_avoid_nested_class */ () => { class C {} return C; }}>x</button>
<button onclick={() => { class D {} return D; /* svelte-ignore perf_avoid_nested_class */ }}>x</button>
{/* svelte-ignore bidirectional_control_characters */ 'a‪'}
