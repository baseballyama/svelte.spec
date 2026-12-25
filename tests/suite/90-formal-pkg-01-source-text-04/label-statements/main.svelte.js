let a = 1, b;
$: b = a * 2;
$: {
	b++;
	break $;
}
$: for (;;) {
	a: {
		break a;
	} break $;
}
export const get = () => b;
