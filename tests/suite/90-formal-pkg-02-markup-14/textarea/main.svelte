<script>
	let v0 = $state.raw("x");
	let v1 = $state.raw(1);
	let v2 = $state.raw(null);

	export function set(i, v) {
		if (i === 0) v0 = v;
		if (i === 1) v1 = v;
		if (i === 2) v2 = v;
	}
</script>

<textarea class="e"> &lt;b>&amp;amp;
 t </textarea>
<textarea class="e">
st</textarea>
<textarea class="e">{v0}</textarea>
<textarea class="e">
a{v1} b
{v2}{v0}</textarea>
<textarea class="e">{v0}
</textarea>
<textarea class="e" value={v0}></textarea>
<textarea class="e" value="
a{v1}{v2}"></textarea>
<textarea class="e" value="plain"></textarea>
<textarea class="e" value={v1}></textarea>
<textarea class="e"></textarea>
