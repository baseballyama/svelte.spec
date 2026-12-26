<script>
	import { t } from './rt.js';
	let { a } = $props();
</script>

<p>{#await t("a", () => a)}<i>{t("'pending'", () => 'pending')}</i>{/await}</p><p>{#await t("a", () => a)}<i>{t("'pending'", () => 'pending')}</i>{:then v}<b>{t("v", () => v)}</b>{/await}</p><p>{#await t("a", () => a)}<i>{t("'pending'", () => 'pending')}</i>{:then}done{:catch e}<u>{t("'caught'", () => 'caught')}</u>{/await}</p><p>{#await t("a", () => a)}<i>{t("'pending'", () => 'pending')}</i>{:catch e}<u>{t("'caught'", () => 'caught')}</u>{/await}</p><p>{#await t("a", () => a) then v}<b>{t("v", () => v)}</b>{/await}</p><p>{#await t("a", () => a) then v}<b>{t("v", () => v)}</b>{:catch e}<u>{t("'caught'", () => 'caught')}</u>{/await}</p><p>{#await t("a", () => a) catch e}<u>{t("'caught'", () => 'caught')}</u>{/await}</p>
