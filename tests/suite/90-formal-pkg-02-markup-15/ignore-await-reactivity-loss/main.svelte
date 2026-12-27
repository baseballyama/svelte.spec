<script>
	let a = $state(1);
	let b = $state(10);
	// a state that is never written would be a plain variable
	export const write = () => b++;
	const later = (x) => new Promise((f) => setTimeout(() => f(x)));
	let shown = $state([]);
	export function op(i) {
		shown[i] = true;
	}

	async function f0() {
		let x;
		{
			x = await later(a);
		}
		return x + b;
	}
	async function f1() {
		let x;
		{
			// svelte-ignore await_reactivity_loss
			x = await later(a);
		}
		return x + b;
	}
	async function f2() {
		let x;
		{
			// svelte-ignore hydration_html_changed
			x = await later(a);
		}
		return x + b;
	}
	async function f3() {
		let x;
		{
			//svelte-ignore hydration_html_changed, await_reactivity_loss prose
			x = await later(a);
		}
		return x + b;
	}
	async function f4() {
		let x;
		{
			// svelte-ignore hydration_html_changed await_reactivity_loss
			x = await later(a);
		}
		return x + b;
	}
	async function f5() {
		let x;
		{
			// svelte-ignore: await_reactivity_loss
			x = await later(a);
		}
		return x + b;
	}
	async function f6() {
		let x;
		{
			// other
			// svelte-ignore await_reactivity_loss
			x = await later(a);
		}
		return x + b;
	}
	async function f7() {
		let x;
		// svelte-ignore await_reactivity_loss
		{
			x = await later(a);
		}
		return x + b;
	}
	async function f8() {
		let x;
		// svelte-ignore await_reactivity_loss
		{
			// svelte-ignore hydration_html_changed
			x = await later(a);
		}
		return x + b;
	}
	async function f9() {
		let x;
		// svelte-ignore hydration_html_changed
		{
			x = await later(a);
		}
		return x + b;
	}
</script>

{#if shown[0]}<p>{await f0()}</p>{/if}
{#if shown[1]}<p>{await f1()}</p>{/if}
{#if shown[2]}<p>{await f2()}</p>{/if}
{#if shown[3]}<p>{await f3()}</p>{/if}
{#if shown[4]}<p>{await f4()}</p>{/if}
{#if shown[5]}<p>{await f5()}</p>{/if}
{#if shown[6]}<p>{await f6()}</p>{/if}
{#if shown[7]}<p>{await f7()}</p>{/if}
{#if shown[8]}<p>{await f8()}</p>{/if}
{#if shown[9]}<p>{await f9()}</p>{/if}
