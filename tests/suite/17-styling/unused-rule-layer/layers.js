/**
 * The names of the layers of the style sheets of the document, in the order in which they are declared.
 * @param {Document} document
 */
export function layerNames(document) {
	/** @type {string[]} */
	const names = [];
	const walk = (/** @type {any} */ rules) => {
		for (const rule of rules) {
			if (rule.constructor.name === 'CSSLayerStatementRule') names.push(...rule.nameList);
			if (rule.constructor.name === 'CSSLayerBlockRule') names.push(rule.name);
			if (rule.cssRules) walk(rule.cssRules);
		}
	};
	for (const sheet of document.styleSheets) walk(sheet.cssRules);
	return [...new Set(names)];
}
