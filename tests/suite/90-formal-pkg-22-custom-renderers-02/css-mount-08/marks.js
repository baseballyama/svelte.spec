/** The marks of the rules in the style elements of the document, sorted; a style sheet that is there
 *  twice gives its mark twice. */
export const marks = () =>
	[...document.querySelectorAll('style')].flatMap((s) => [...s.textContent.matchAll(/--mark:\s*(\w+)/g)].map((m) => m[1])).sort();
