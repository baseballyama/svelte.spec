<script>
	let v0 = $state('<b>x<\/b> &amp;');
	let v1 = $state('');
	let v2 = $state(0);
	let v3 = $state(false);
	let v4 = $state(NaN);
	let v5 = $state(5);
	let v6 = $state(null);
	let v7 = $state(undefined);
	let v8 = $state(true);
	let x = $state('c');
</script>

<div contenteditable="true" bind:textContent={v0}><i>child {x}</i></div>
<div contenteditable="true" bind:textContent={v1}><i>child {x}</i></div>
<div contenteditable="true" bind:textContent={v2}><i>child {x}</i></div>
<div contenteditable="true" bind:textContent={v3}><i>child {x}</i></div>
<div contenteditable="true" bind:textContent={v4}><i>child {x}</i></div>
<div contenteditable="true" bind:textContent={v5}><i>child {x}</i></div>
<div contenteditable="true" bind:textContent={v6}><i>child {x}</i></div>
<div contenteditable="true" bind:textContent={v7}><i>child {x}</i></div>
<div contenteditable="true" bind:textContent={v8}><i>child {x}</i></div>
