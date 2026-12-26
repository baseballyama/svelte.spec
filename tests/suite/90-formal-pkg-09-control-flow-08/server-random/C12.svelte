<script>
	import { host, t } from './rt.js';
	let { a, c, n, xs } = $props();
	const p0 = host(0, ["second"]);
	const p1 = host(1, []);
	const p2 = host(2, [{"throw":"thrown"}]);
</script>

<b data-v={t("c", () => c)}><b data-v={t("c", () => c)}>{#await t("c ? c : p2", () => c ? c : p2) then x2}{t("a", () => a)} {/await}{#if t("a", () => a)}<b data-v={t("a", () => a)}>{t("c", () => c)}</b>{/if}</b></b>
