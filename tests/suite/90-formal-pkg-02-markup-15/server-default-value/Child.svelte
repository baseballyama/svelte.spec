<script>
	let { d, v, c, k, t } = $props();
</script>

<input data-a="1" defaultValue={d} data-b="2" /><input defaultValue={d} value={v} /><input value="s" defaultValue="d" /><input type="checkbox" defaultChecked={c} /><input type="checkbox" checked={k} defaultChecked={c} /><input type="radio" defaultChecked /><p defaultValue={d} defaultChecked={c} id="p">t</p><input defaultvalue={d} /><select defaultValue={d} id="s"></select><select defaultChecked={c} id="r"></select><textarea defaultValue={d} value={t} defaultChecked={c} id="t"></textarea>
