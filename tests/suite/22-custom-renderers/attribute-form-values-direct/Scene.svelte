<svelte:options customRenderer="./renderer.js" />

<script>
	let v = $state(true);
	export function set(next) {
		v = next;
	}
</script>

<input value={v} />
<input checked={v} />
<option selected={v}></option>
<input defaultValue={v} />
<input defaultChecked={v} />
<input {...{ defaultValue: v }} />
<input {...{ defaultChecked: v }} />
