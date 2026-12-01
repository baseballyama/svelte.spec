import { defineTest } from '#harness';

export default defineTest({
	spec: ["markup.raw-text.content","markup.element.script","markup.element.server-raw","text.charref.no-other-decoding"],
	description: "A nested script element contains raw text up to `</script>`, without decoding or expression tags",
	kind: "runtime",
	html: "<div><script type=\"text/plain\">a < b && {c} &amp; </div></script></div>",
	test: ({ target, assert }) => {
		const [script] = target.querySelectorAll('script');
		assert.equal(script.textContent, 'a < b && {c} &amp; </div>');
	}
});
