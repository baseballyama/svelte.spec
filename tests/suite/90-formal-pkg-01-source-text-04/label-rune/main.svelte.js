export function f() {
	$: $effect(() => {});
}
$: f;
