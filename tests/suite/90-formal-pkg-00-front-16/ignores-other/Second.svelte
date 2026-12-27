<!-- svelte-ignore perf_avoid_nested_class -->
<script　  module　  >
	const f = () => () => { class A {} return A; };
</script　  >

<!-- the comment before the first script ends here -->
<script　  >
	let n = $state('s');
	// svelte-ignore state_referenced_locally
	let a = n;
	let b = n;
	const g = () => () => { n = 't'; class B {} return B; };
</script　  >
<p　  title　  =　  {a}　  >{b}</p　  ><!-- svelte-ignore a11y_missing_attribute --><img　  class:on　  =　  {a}　  ><img　  >
