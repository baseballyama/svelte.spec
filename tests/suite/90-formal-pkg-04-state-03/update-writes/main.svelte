<svelte:options runes={true} />

<script>
	let v0;
	let v1;
	let v2;
	let v3;
	let v4;
	let v5;
	let v6;
	let v7;
	let v8;
	let v9;
	let v10;
	export function setv0() {
		v0 = {};
	}
	export function setv1() {
		v1 ??= {};
	}
	export function setv2() {
		v2++;
	}
	export function setv3() {
		[v3] = [{}];
	}
	export function setv4() {
		({ a: v4 } = { a: {} });
	}
	export function setv5() {
		[...v5] = [{}];
	}
	export function setv6() {
		[v6 = {}] = [];
	}
	export function setv7() {
		const fv7 = () => (v7 = {});
	}
</script>

<input bind:value={v8} />
<p bind:this={v9}></p>
<button onclick={() => (v10 = {})}>x</button>
{v0}{v1}{v2}{v3}{v4}{v5}{v6}{v7}{v8}{v9}{v10}
