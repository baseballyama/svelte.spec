<script>
	let a = $state('a<b>&amp;"<\/textarea>');
	let n = $state(null);
	let u = $state(undefined);
	let z = $state(0);
	let f = $state(false);
	let l = $state([1, 'x']);
</script>

<textarea value={a}></textarea>
<textarea value={z} id="b"></textarea>
<textarea value={n}></textarea>
<textarea value={u}></textarea>
<textarea value={f}></textarea>
<textarea value={l}></textarea>
<textarea value="
x"></textarea>
<textarea> text
</textarea>
<textarea>

x</textarea>
<textarea>a {a}
{n}{z}</textarea>
<textarea id="c">{z}</textarea>
<textarea>

{z}</textarea>
<textarea></textarea>
