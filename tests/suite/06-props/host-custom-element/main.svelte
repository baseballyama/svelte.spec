<script>
	import './Stepper.svelte';

	let count = $state(0);
	let target = $state('');
</script>

<x-props-host-stepper
	onincrement={(event) => {
		count += 1;
		target = event.target.localName;
	}}
></x-props-host-stepper>
<p>{count} {target}</p>
