<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<H1 aria-activedescendant={x}></H1>
<audio aria-activedescendant={x}></audio>
<button aria-activedescendant={x}></button>
<canvas aria-activedescendant={x}></canvas>
<datalist aria-activedescendant={x}></datalist>
<dialog aria-activedescendant={x}></dialog>
<embed aria-activedescendant={x}>
<input aria-activedescendant={x}>
<menuitem aria-activedescendant={x}></menuitem>
<option aria-activedescendant={x}></option>
<select aria-activedescendant={x}></select>
<summary aria-activedescendant={x}></summary>
<svelte:element this={tag} aria-activedescendant={x}></svelte:element>
<td aria-activedescendant={x}></td>
<textarea aria-activedescendant={x}></textarea>
<th aria-activedescendant={x}></th>
<tr aria-activedescendant={x}></tr>
<video aria-activedescendant={x}></video>
