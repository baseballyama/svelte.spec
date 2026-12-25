<script>
	let v0 = $state('<b>&amp;<\/b>');
	let v1 = $state('a\nb');
	let v2 = $state(0);
	let v3 = $state(false);
	let v4 = $state(NaN);
	let v5 = $state('');
	let v6 = $state(null);
	let v7 = $state(undefined);
	let v8 = $state(' ');
</script>

<textarea id="t0" bind:value={v0}>child &lt;c></textarea>
<textarea id="t1" bind:value={v1}>child &lt;c></textarea>
<textarea id="t2" bind:value={v2}>child &lt;c></textarea>
<textarea id="t3" bind:value={v3}>child &lt;c></textarea>
<textarea id="t4" bind:value={v4}>child &lt;c></textarea>
<textarea id="t5" bind:value={v5}>child &lt;c></textarea>
<textarea id="t6" bind:value={v6}>child &lt;c></textarea>
<textarea id="t7" bind:value={v7}>child &lt;c></textarea>
<textarea id="t8" bind:value={v8}>child &lt;c></textarea>
<textarea bind:value={v0}></textarea>
<textarea bind:value={v7}></textarea>
