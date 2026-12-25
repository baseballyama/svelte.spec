<script>
	let v0 = $state.raw(1);
	let v1 = $state.raw("yes");
	let v2 = $state.raw("k");
	let v3 = $state.raw([0]);
	let v4 = $state.raw(undefined);
	let v5 = $state.raw(undefined);
	let v6 = $state.raw(undefined);

	export const get = () => [v0, v1, v2, v3, v4, v5, v6];
	export function set(i, v) {
		if (i === 0) v0 = v;
		if (i === 1) v1 = v;
		if (i === 2) v2 = v;
		if (i === 3) v3 = v;
		if (i === 4) v4 = v;
		if (i === 5) v5 = v;
		if (i === 6) v6 = v;
	}
</script>

<div class="e" contenteditable bind:textContent={v4}>valueless {v0}<b title={v0}>{v0}<i>n={v0}</i></b>{#if v1 === "yes"}[then {v0}]{:else}[else <u title={"t" + String(v0)}>{v0}</u>]{/if}{#key v2}<s>{v0}</s>{/key}{#each v3 as _}<q>{v0}</q>{/each}</div>
<div class="e" contenteditable="true" bind:textContent={v5}>true {v0}<b title={v0}>{v0}<i>n={v0}</i></b>{#if v1 === "yes"}[then {v0}]{:else}[else <u title={"t" + String(v0)}>{v0}</u>]{/if}{#key v2}<s>{v0}</s>{/key}{#each v3 as _}<q>{v0}</q>{/each}</div>
<div class="e" contenteditable>unbound {v0}<b title={v0}>{v0}<i>n={v0}</i></b>{#if v1 === "yes"}[then {v0}]{:else}[else <u title={"t" + String(v0)}>{v0}</u>]{/if}{#key v2}<s>{v0}</s>{/key}{#each v3 as _}<q>{v0}</q>{/each}</div>
<div class="e" contenteditable bind:innerHTML={v6}>html {v0}<b title={v0}>n={v0}</b></div>
