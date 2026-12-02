<script>
	import Inner from './Inner.svelte';

	let readonly_undefined = $state();
	let readonlyWithDefault_undefined = $state();
	let binding_undefined = $state();
	let readonly_defined = $state(0);
	let readonlyWithDefault_defined = $state(0);
	let binding_defined = $state(0);
	let bind_readonly_undefined = $state();
	let bind_binding_undefined = $state();
	let bind_readonly_defined = $state(0);
	let bind_binding_defined = $state(0);

	function setAll(v) {
		readonly_undefined = v;
		readonlyWithDefault_undefined = v;
		binding_undefined = v;
		readonly_defined = v;
		readonlyWithDefault_defined = v;
		binding_defined = v;
		bind_readonly_undefined = v;
		bind_binding_undefined = v;
		bind_readonly_defined = v;
		bind_binding_defined = v;
	}
</script>

<Inner readonly={readonly_undefined} readonlyWithDefault={readonlyWithDefault_undefined} binding={binding_undefined} />
<Inner readonly={readonly_defined} readonlyWithDefault={readonlyWithDefault_defined} binding={binding_defined} />
<Inner bind:readonly={bind_readonly_undefined} readonlyWithDefault={readonlyWithDefault_undefined} bind:binding={bind_binding_undefined} />
<Inner bind:readonly={bind_readonly_defined} readonlyWithDefault={readonlyWithDefault_defined} bind:binding={bind_binding_defined} />

<output>{readonly_undefined} {readonlyWithDefault_undefined} {binding_undefined} {readonly_defined} {readonlyWithDefault_defined} {binding_defined} {bind_readonly_undefined} {bind_binding_undefined} {bind_readonly_defined} {bind_binding_defined}</output>

<button onclick={() => setAll(10)}>all 10</button>
<button onclick={() => setAll(undefined)}>all undefined</button>
