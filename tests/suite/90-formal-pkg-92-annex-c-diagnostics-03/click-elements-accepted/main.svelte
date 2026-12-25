<script>
	let { x, tag, rest, onclick } = $props();
	function f() {}
</script>

<audio onclick={f}>x</audio>
<button onclick={f}>x</button>
<canvas onclick={f}>x</canvas>
<datalist onclick={f}></datalist>
<dialog onclick={f}>x</dialog>
<embed onclick={f}>
<input onclick={f}>
<menuitem onclick={f}>x</menuitem>
<option onclick={f}>x</option>
<select onclick={f}>x</select>
<summary onclick={f}>x</summary>
<svelte:element this={tag} onclick={f}>x</svelte:element>
<td onclick={f}>x</td>
<textarea onclick={f}>x</textarea>
<th onclick={f}>x</th>
<tr onclick={f}></tr>
<video onclick={f}>x</video>
<a href="/" onclick={f}>x</a>
<a href={x} onclick={f}>x</a>
<a href onclick={f}>x</a>
<area href={x} onclick={f}>
